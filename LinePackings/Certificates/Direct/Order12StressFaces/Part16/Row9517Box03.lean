module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box9517_3_start : Option (Grid 12) := box9517_3_startRows.map Grid.ofRows
private theorem box9517_3_start_eq : (some (angleStart row9517Pattern row9517Cuts (204896190859312, 205265626766245))) = box9517_3_start := by decide +kernel

private def box9517_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_start.bind (run row9517Orientation.signs 32 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310321092baba75403143802140431075ba403143804310403143804021))).map Grid.toRows)
private def box9517_3_gram0_run0 : Option (Grid 12) := box9517_3_gram0_run0Rows.map Grid.ofRows
private theorem box9517_3_gram0_run0_eq : (box9517_3_start.bind (run row9517Orientation.signs 32 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310321092baba75403143802140431075ba403143804310403143804021)) = box9517_3_gram0_run0 := by decide +kernel

private def box9517_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_gram0_run0.bind (run row9517Orientation.signs 6 0x403143804310403143804310))).map Grid.toRows)
private def box9517_3_gram0_run32 : Option (Grid 12) := box9517_3_gram0_run32Rows.map Grid.ofRows
private theorem box9517_3_gram0_run32_eq : (box9517_3_gram0_run0.bind (run row9517Orientation.signs 6 0x403143804310403143804310)) = box9517_3_gram0_run32 := by decide +kernel

private theorem box9517_3_gram0_run : box9517_3_start.bind (run row9517Orientation.signs 38 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310321092baba75403143802140431075ba403143804310403143804021) = box9517_3_gram0_run32 :=
  run_from_eq row9517Orientation.signs 32 6 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310321092baba75403143802140431075ba403143804310403143804021 box9517_3_gram0_run0_eq (box9517_3_gram0_run32_eq)

private def box9517_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_3_gram0_run32 0 0 5 6 (111046945961443) false).map Grid.toRows)
private def box9517_3_gram0_left : Option (Grid 12) := box9517_3_gram0_leftRows.map Grid.ofRows
private theorem box9517_3_gram0_left_eq : splitChild? row9517Orientation.signs box9517_3_gram0_run32 0 0 5 6 (111046945961443) false = box9517_3_gram0_left := by decide +kernel

private def box9517_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_3_gram0_run32 0 0 5 6 (111046945961443) true).map Grid.toRows)
private def box9517_3_gram0_right : Option (Grid 12) := box9517_3_gram0_rightRows.map Grid.ofRows
private theorem box9517_3_gram0_right_eq : splitChild? row9517Orientation.signs box9517_3_gram0_run32 0 0 5 6 (111046945961443) true = box9517_3_gram0_right := by decide +kernel

private def box9517_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_gram0_left.bind (run row9517Orientation.signs 5 0x82412130b26581433240))).map Grid.toRows)
private def box9517_3_gram1_run0 : Option (Grid 12) := box9517_3_gram1_run0Rows.map Grid.ofRows
private theorem box9517_3_gram1_run0_eq : (box9517_3_gram0_left.bind (run row9517Orientation.signs 5 0x82412130b26581433240)) = box9517_3_gram1_run0 := by decide +kernel

private theorem box9517_3_gram1_run : box9517_3_gram0_left.bind (run row9517Orientation.signs 5 0x82412130b26581433240) = box9517_3_gram1_run0 :=
  box9517_3_gram1_run0_eq

private def box9517_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_3_gram1_run0 0 0 6 9 (-113378073571005) false).map Grid.toRows)
private def box9517_3_gram1_left : Option (Grid 12) := box9517_3_gram1_leftRows.map Grid.ofRows
private theorem box9517_3_gram1_left_eq : splitChild? row9517Orientation.signs box9517_3_gram1_run0 0 0 6 9 (-113378073571005) false = box9517_3_gram1_left := by decide +kernel

private def box9517_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_3_gram1_run0 0 0 6 9 (-113378073571005) true).map Grid.toRows)
private def box9517_3_gram1_right : Option (Grid 12) := box9517_3_gram1_rightRows.map Grid.ofRows
private theorem box9517_3_gram1_right_eq : splitChild? row9517Orientation.signs box9517_3_gram1_run0 0 0 6 9 (-113378073571005) true = box9517_3_gram1_right := by decide +kernel

private def box9517_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_gram1_left.bind (run row9517Orientation.signs 11 0xb29692b8b29882b6864282408241218482b686b99264))).map Grid.toRows)
private def box9517_3_gram2_run0 : Option (Grid 12) := box9517_3_gram2_run0Rows.map Grid.ofRows
private theorem box9517_3_gram2_run0_eq : (box9517_3_gram1_left.bind (run row9517Orientation.signs 11 0xb29692b8b29882b6864282408241218482b686b99264)) = box9517_3_gram2_run0 := by decide +kernel

private theorem box9517_3_gram2_run : box9517_3_gram1_left.bind (run row9517Orientation.signs 11 0xb29692b8b29882b6864282408241218482b686b99264) = box9517_3_gram2_run0 :=
  box9517_3_gram2_run0_eq

def box9517_3_gram2 : Tree 12 := .close 11 0xb29692b8b29882b6864282408241218482b686b99264
private theorem box9517_3_gram2_checked : box9517_3_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box9517_3_gram2_run (by decide +kernel)

private def box9517_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_gram1_right.bind (run row9517Orientation.signs 32 0x82b64295864240314321438082402130321092b882b642952184864292b882b64295864240314321438082402130321092b84295218440314321438082402130321092b8429540314321438082402130321092b84031432143808240213032104031432143802130321040314321438021303210218481434031432121303210218481438241432121303210218482b68694))).map Grid.toRows)
private def box9517_3_gram3_run0 : Option (Grid 12) := box9517_3_gram3_run0Rows.map Grid.ofRows
private theorem box9517_3_gram3_run0_eq : (box9517_3_gram1_right.bind (run row9517Orientation.signs 32 0x82b64295864240314321438082402130321092b882b642952184864292b882b64295864240314321438082402130321092b84295218440314321438082402130321092b8429540314321438082402130321092b84031432143808240213032104031432143802130321040314321438021303210218481434031432121303210218481438241432121303210218482b68694)) = box9517_3_gram3_run0 := by decide +kernel

private def box9517_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_gram3_run0.bind (run row9517Orientation.signs 32 0x82b64295864240314321438082402130321092b882b642952184864292b882b64295864240314321438082402130321092b84295218440314321438082402130321092b84295403143214380824021303210))).map Grid.toRows)
private def box9517_3_gram3_run32 : Option (Grid 12) := box9517_3_gram3_run32Rows.map Grid.ofRows
private theorem box9517_3_gram3_run32_eq : (box9517_3_gram3_run0.bind (run row9517Orientation.signs 32 0x82b64295864240314321438082402130321092b882b642952184864292b882b64295864240314321438082402130321092b84295218440314321438082402130321092b84295403143214380824021303210)) = box9517_3_gram3_run32 := by decide +kernel

private def box9517_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_gram3_run32.bind (run row9517Orientation.signs 9 0x82b642958642403143214380824021303210))).map Grid.toRows)
private def box9517_3_gram3_run64 : Option (Grid 12) := box9517_3_gram3_run64Rows.map Grid.ofRows
private theorem box9517_3_gram3_run64_eq : (box9517_3_gram3_run32.bind (run row9517Orientation.signs 9 0x82b642958642403143214380824021303210)) = box9517_3_gram3_run64 := by decide +kernel

private theorem box9517_3_gram3_run : box9517_3_gram1_right.bind (run row9517Orientation.signs 73 0x82b64295864240314321438082402130321092b882b642952184864292b882b64295864240314321438082402130321092b84295218440314321438082402130321092b8429540314321438082402130321092b84031432143808240213032104031432143802130321040314321438021303210218481434031432121303210218481438241432121303210218482b68694) = box9517_3_gram3_run64 :=
  run_from_eq row9517Orientation.signs 32 41 0x82b64295864240314321438082402130321092b882b642952184864292b882b64295864240314321438082402130321092b84295218440314321438082402130321092b8429540314321438082402130321092b84031432143808240213032104031432143802130321040314321438021303210218481434031432121303210218481438241432121303210218482b68694 box9517_3_gram3_run0_eq (run_from_eq row9517Orientation.signs 32 9 0x82b64295864240314321438082402130321092b882b642952184864292b882b64295864240314321438082402130321092b84295218440314321438082402130321092b84295403143214380824021303210 box9517_3_gram3_run32_eq (box9517_3_gram3_run64_eq))

private def box9517_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_3_gram3_run64 0 0 5 6 (63937605559042) false).map Grid.toRows)
private def box9517_3_gram3_left : Option (Grid 12) := box9517_3_gram3_leftRows.map Grid.ofRows
private theorem box9517_3_gram3_left_eq : splitChild? row9517Orientation.signs box9517_3_gram3_run64 0 0 5 6 (63937605559042) false = box9517_3_gram3_left := by decide +kernel

private def box9517_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_3_gram3_run64 0 0 5 6 (63937605559042) true).map Grid.toRows)
private def box9517_3_gram3_right : Option (Grid 12) := box9517_3_gram3_rightRows.map Grid.ofRows
private theorem box9517_3_gram3_right_eq : splitChild? row9517Orientation.signs box9517_3_gram3_run64 0 0 5 6 (63937605559042) true = box9517_3_gram3_right := by decide +kernel

private def box9517_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_gram3_left.bind (run row9517Orientation.signs 13 0xb86286428632824142802130321082b6b2652184864242808240))).map Grid.toRows)
private def box9517_3_gram4_run0 : Option (Grid 12) := box9517_3_gram4_run0Rows.map Grid.ofRows
private theorem box9517_3_gram4_run0_eq : (box9517_3_gram3_left.bind (run row9517Orientation.signs 13 0xb86286428632824142802130321082b6b2652184864242808240)) = box9517_3_gram4_run0 := by decide +kernel

private theorem box9517_3_gram4_run : box9517_3_gram3_left.bind (run row9517Orientation.signs 13 0xb86286428632824142802130321082b6b2652184864242808240) = box9517_3_gram4_run0 :=
  box9517_3_gram4_run0_eq

def box9517_3_gram4 : Tree 12 := .close 13 0xb86286428632824142802130321082b6b2652184864242808240
private theorem box9517_3_gram4_checked : box9517_3_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box9517_3_gram4_run (by decide +kernel)

private def box9517_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_gram3_right.bind (run row9517Orientation.signs 19 0xb682864286328241428021303210b29882b62184925454634082536286426342804242808240))).map Grid.toRows)
private def box9517_3_gram5_run0 : Option (Grid 12) := box9517_3_gram5_run0Rows.map Grid.ofRows
private theorem box9517_3_gram5_run0_eq : (box9517_3_gram3_right.bind (run row9517Orientation.signs 19 0xb682864286328241428021303210b29882b62184925454634082536286426342804242808240)) = box9517_3_gram5_run0 := by decide +kernel

private theorem box9517_3_gram5_run : box9517_3_gram3_right.bind (run row9517Orientation.signs 19 0xb682864286328241428021303210b29882b62184925454634082536286426342804242808240) = box9517_3_gram5_run0 :=
  box9517_3_gram5_run0_eq

def box9517_3_gram5 : Tree 12 := .close 19 0xb682864286328241428021303210b29882b62184925454634082536286426342804242808240
private theorem box9517_3_gram5_checked : box9517_3_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box9517_3_gram5_run (by decide +kernel)

def box9517_3_gram3 : Tree 12 := .split 73 0x82b64295864240314321438082402130321092b882b642952184864292b882b64295864240314321438082402130321092b84295218440314321438082402130321092b8429540314321438082402130321092b84031432143808240213032104031432143802130321040314321438021303210218481434031432121303210218481438241432121303210218482b68694 5 6 (63937605559042) box9517_3_gram4 box9517_3_gram5
private theorem box9517_3_gram3_checked : box9517_3_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box9517_3_gram3_run box9517_3_gram3_left_eq box9517_3_gram3_right_eq box9517_3_gram4_checked box9517_3_gram5_checked

def box9517_3_gram1 : Tree 12 := .split 5 0x82412130b26581433240 6 9 (-113378073571005) box9517_3_gram2 box9517_3_gram3
private theorem box9517_3_gram1_checked : box9517_3_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box9517_3_gram1_run box9517_3_gram1_left_eq box9517_3_gram1_right_eq box9517_3_gram2_checked box9517_3_gram3_checked

private def box9517_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_gram0_right.bind (run row9517Orientation.signs 32 0x108480545463814343824082536250628042824140314321548042802130321065b885b682b686b5218460848654635454638143536250628241403185402130431065b885b682b686b52184608486546354546353625062824143808540324085b682b6608486546354546381435362506260314031438085403240213043106354546353625062603140316354546353624380324043106354546353626354546353624031438032404310b2a5ba7563545463536263426571756140314380324043105164403143804310))).map Grid.toRows)
private def box9517_3_gram6_run0 : Option (Grid 12) := box9517_3_gram6_run0Rows.map Grid.ofRows
private theorem box9517_3_gram6_run0_eq : (box9517_3_gram0_right.bind (run row9517Orientation.signs 32 0x108480545463814343824082536250628042824140314321548042802130321065b885b682b686b5218460848654635454638143536250628241403185402130431065b885b682b686b52184608486546354546353625062824143808540324085b682b6608486546354546381435362506260314031438085403240213043106354546353625062603140316354546353624380324043106354546353626354546353624031438032404310b2a5ba7563545463536263426571756140314380324043105164403143804310)) = box9517_3_gram6_run0 := by decide +kernel

private def box9517_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_gram6_run0.bind (run row9517Orientation.signs 32 0x108480545463814343824082536250628042824140314321548042802130321065b885b682b686b5218460848654635454638143536250628241403185402130431065b885b682b686b52184608486546354546353625062824143808540324085b682b660848654635454638143536250626031403143808540324021304310635454635362506260314031))).map Grid.toRows)
private def box9517_3_gram6_run32 : Option (Grid 12) := box9517_3_gram6_run32Rows.map Grid.ofRows
private theorem box9517_3_gram6_run32_eq : (box9517_3_gram6_run0.bind (run row9517Orientation.signs 32 0x108480545463814343824082536250628042824140314321548042802130321065b885b682b686b5218460848654635454638143536250628241403185402130431065b885b682b686b52184608486546354546353625062824143808540324085b682b660848654635454638143536250626031403143808540324021304310635454635362506260314031)) = box9517_3_gram6_run32 := by decide +kernel

private def box9517_3_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_gram6_run32.bind (run row9517Orientation.signs 32 0x108480545463814343824082536250628042824140314321548042802130321065b885b682b686b5218460848654635454638143536250628241403185402130431065b885b682b686b52184))).map Grid.toRows)
private def box9517_3_gram6_run64 : Option (Grid 12) := box9517_3_gram6_run64Rows.map Grid.ofRows
private theorem box9517_3_gram6_run64_eq : (box9517_3_gram6_run32.bind (run row9517Orientation.signs 32 0x108480545463814343824082536250628042824140314321548042802130321065b885b682b686b5218460848654635454638143536250628241403185402130431065b885b682b686b52184)) = box9517_3_gram6_run64 := by decide +kernel

private def box9517_3_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_3_gram6_run64.bind (run row9517Orientation.signs 6 0x108480545463814343824082))).map Grid.toRows)
private def box9517_3_gram6_run96 : Option (Grid 12) := box9517_3_gram6_run96Rows.map Grid.ofRows
private theorem box9517_3_gram6_run96_eq : (box9517_3_gram6_run64.bind (run row9517Orientation.signs 6 0x108480545463814343824082)) = box9517_3_gram6_run96 := by decide +kernel

private theorem box9517_3_gram6_run : box9517_3_gram0_right.bind (run row9517Orientation.signs 102 0x108480545463814343824082536250628042824140314321548042802130321065b885b682b686b5218460848654635454638143536250628241403185402130431065b885b682b686b52184608486546354546353625062824143808540324085b682b6608486546354546381435362506260314031438085403240213043106354546353625062603140316354546353624380324043106354546353626354546353624031438032404310b2a5ba7563545463536263426571756140314380324043105164403143804310) = box9517_3_gram6_run96 :=
  run_from_eq row9517Orientation.signs 32 70 0x108480545463814343824082536250628042824140314321548042802130321065b885b682b686b5218460848654635454638143536250628241403185402130431065b885b682b686b52184608486546354546353625062824143808540324085b682b6608486546354546381435362506260314031438085403240213043106354546353625062603140316354546353624380324043106354546353626354546353624031438032404310b2a5ba7563545463536263426571756140314380324043105164403143804310 box9517_3_gram6_run0_eq (run_from_eq row9517Orientation.signs 32 38 0x108480545463814343824082536250628042824140314321548042802130321065b885b682b686b5218460848654635454638143536250628241403185402130431065b885b682b686b52184608486546354546353625062824143808540324085b682b660848654635454638143536250626031403143808540324021304310635454635362506260314031 box9517_3_gram6_run32_eq (run_from_eq row9517Orientation.signs 32 6 0x108480545463814343824082536250628042824140314321548042802130321065b885b682b686b5218460848654635454638143536250628241403185402130431065b885b682b686b52184 box9517_3_gram6_run64_eq (box9517_3_gram6_run96_eq)))

def box9517_3_gram6 : Tree 12 := .close 102 0x108480545463814343824082536250628042824140314321548042802130321065b885b682b686b5218460848654635454638143536250628241403185402130431065b885b682b686b52184608486546354546353625062824143808540324085b682b6608486546354546381435362506260314031438085403240213043106354546353625062603140316354546353624380324043106354546353626354546353624031438032404310b2a5ba7563545463536263426571756140314380324043105164403143804310
private theorem box9517_3_gram6_checked : box9517_3_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box9517_3_gram6_run (by decide +kernel)

def box9517_3_gram0 : Tree 12 := .split 38 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310321092baba75403143802140431075ba403143804310403143804021 5 6 (111046945961443) box9517_3_gram1 box9517_3_gram6
private theorem box9517_3_gram0_checked : box9517_3_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_3_start = true :=
  Tree.checkToFrom_split_eq box9517_3_gram0_run box9517_3_gram0_left_eq box9517_3_gram0_right_eq box9517_3_gram1_checked box9517_3_gram6_checked

def box9517_3 : CoherenceTree 12 := .box box9517_3_gram0

theorem box9517_3_checked : box9517_3.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box9517_3_gram0)
    box9517_3_start_eq box9517_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
